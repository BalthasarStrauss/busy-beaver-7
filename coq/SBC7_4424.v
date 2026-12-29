(* SBC7_4424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4424_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1LA0RD_---1RF_0RA0RB_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_4424_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1RA1LF_1RD0RA_0LB1LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_4424_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1RA1LF_1RD0RA_0LB1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_4424_03 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1RA1LF_1RD1RG_0LB0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4424_04 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1RE---_0LF1LA_0RA1LF_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LE0RD_1LE---_0RF1RA_0LA1RF_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4424_05 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0LD_1RE0LA_0RF0LB_0LA1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4424_06 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE1LD_0RB0RA_1RD1RF_1LA0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4424_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE1LD_0RB0RA_1RD1RF_1LA1RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4424_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LB_0LB0RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RB_0RB0LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4424_09 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LB_1RB0RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RB_1LB0LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4424_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LB_1RB0RF_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RB_1LB0LF_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4424_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_0LB0RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_0RB0LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4424_12 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_1RB0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_1LB0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4424_13 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_1RB0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_1LB0LA_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4424_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_1RB0RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_1LB0LF_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
