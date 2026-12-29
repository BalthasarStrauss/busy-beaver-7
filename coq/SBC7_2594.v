(* SBC7_2594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_2594_00 : ~halts (TM_from_str "1RB0LD_0RC0LC_0RD0RA_1LE1RB_0LF---_0LG0LC_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RC_0LD0LA_1RE1LB_0RF---_0RG0RC_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_2594_01 : ~halts (TM_from_str "1RB0LD_0RC0LC_0RD0RA_1LE1RB_0LF---_0LG1LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RC_0LD0LA_1RE1LB_0RF---_0RG1RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_2594_02 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD1RA_0LE0RF_1LB1LC_0LC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2594_03 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD1RG_0LE0RG_0RA1LF_0LA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD1LG_0RE0LG_0LA1RF_0RA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2594_04 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0LG_0RE1LF_1LF1RA_0LA---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2594_05 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0LG_0RE1LF_1LF1RA_0LA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2594_06 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0LG_0RE1RF_1LF1RA_0LA---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2594_07 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0LG_0RE1RF_1LF1RA_0LA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2594_08 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RG_1LE0RA_0LA0LF_0RD---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2594_09 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RG_1LE0RA_0LA1LF_0LA---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2594_10 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RG_1RE0RA_0LF---_0LA1LF_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2594_11 : ~halts (TM_from_str "1RB0LD_0RC0LD_0LD0RE_1RE0LE_1RF0RF_1LA0LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2594_12 : ~halts (TM_from_str "1RB0LD_0RC0LD_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2594_13 : ~halts (TM_from_str "1RB0LD_0RC0LD_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2594_14 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LA---_1RE1LA_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
