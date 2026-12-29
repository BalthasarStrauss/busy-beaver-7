(* SBC7_4370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4370_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD1LD_1LE---_1LA1LB_1RD1RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD1RD_1RE---_1RA1RB_1LD1LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4370_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD1RF_1LE0LB_0RF1LC_1RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD1LF_1RE0RB_0LF1RC_1LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_4370_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0RD_1LE1RA_1LF---_0LA0RF_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=011101 d1a=0111 *)
Lemma sbc7_4370_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LC1LD_0LE---_1LA1LB_1RA0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RC1RD_0RE---_1RA1RB_1LA0LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_4370_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LC1LD_1LE1LA_1RB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RC1RD_1RE1RA_1LB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4370_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD---_1LE0RA_1LA0LD_0LD0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD---_1RE0LA_1RA0RD_0RD0LG_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4370_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE---_1LF0LC_0RG0LC_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4370_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE---_1LF0LC_0RG0LC_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_4370_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE---_1LF1LE_0RC1RG_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4370_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4370_10 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4370_11 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4370_12 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=000111 d1a=- *)
Lemma sbc7_4370_13 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_0LE0RB_1LA0LC_1RD---_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;0;1;1;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4370_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RA_1LE---_1LA0LD_0LC0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LA_1RE---_1RA0RD_0RC0LG_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
