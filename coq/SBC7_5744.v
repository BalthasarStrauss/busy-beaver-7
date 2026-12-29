(* SBC7_5744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_5744_00 : ~halts (TM_from_str "1RB0RE_0LC0RC_0LF1LD_0LE1RA_1LC1RG_1RG0RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_5744_01 : ~halts (TM_from_str "1RB0RE_0LC0RC_0LF1LD_0LE1RA_1LC1RG_1RG1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5744_02 : ~halts (TM_from_str "1RB0RE_0LC0RC_0LF1RD_1LE0RG_0RA0LB_1RG1RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5744_03 : ~halts (TM_from_str "1RB0RE_0LC0RC_0LF1RD_1LE1RG_0RA0LB_1RG1RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_5744_04 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1LC0LG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_5744_05 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1LC0LG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5744_06 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1RC0LG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5744_07 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF---_1RC0LG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5744_08 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF0RG_1RB1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5744_09 : ~halts (TM_from_str "1RB0RE_0LC0RC_0RD1RC_1LE1RA_0LF0RG_1RC1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5744_10 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD0LC_1RA0LE_1RF0LA_0RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD0RC_1LA0RE_1LF0RA_0LG---_1RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5744_11 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD0RD_1LA0RF_1LC0LE_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD0LD_1RA0LF_1RC0RE_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5744_12 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1LC_0LE0LA_0LF0RG_0RG---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD1RC_0RE0RA_0RF0LG_0LG---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5744_13 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1LC_0LE0LA_0LF0RG_1RD---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD1RC_0RE0RA_0RF0LG_1LD---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5744_14 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1LC_1RA0LF_1RD0RF_0LG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1RD1RC_1LA0RF_1LD0LF_0RG0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
