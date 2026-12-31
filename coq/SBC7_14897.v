(* SBC7_14897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14897_00 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14897_01 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD0LE_0LC---_1LF1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14897_02 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD1RE_1LA1LG_0RF0LF_1LD1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14897_03 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LD_0LE0LA_0RF1RF_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14897_04 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LD0RD_1LA1RE_0LC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB0LC_1RD0LD_1RA1LE_0RC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14897_05 : ~halts (TM_from_str "1RB0RE_1LB1LC_0RD0LF_1RA1LD_1LF0LC_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_0LD0RF_1LA1RD_1RF0RC_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14897_06 : ~halts (TM_from_str "1RB0RE_1LB1LC_0RD0LF_1RA1LD_1LF1RA_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_0LD0RF_1LA1RD_1RF1LA_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14897_07 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LC_1RA0LF_0RD1RA_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RC_1LA0RF_0LD1LA_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14897_08 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1RA_0LE---_1LF0RC_1RC0LG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14897_09 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1RA_0LE---_1LF0RC_1RC0LG_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14897_10 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1RF_1LE1LG_1RB0LC_0LA0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1LF_1RE1RG_1LB0RC_0RA0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14897_11 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1RF_1LE1LG_1RB0LC_0LD0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1LF_1RE1RG_1LB0RC_0RD0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14897_12 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD0LD_1LG0RE_1RA0LF_1LC---_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD0RD_1RG0LE_1LA0RF_1RC---_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14897_13 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD0LF_---1LE_1LF1RF_0LA0RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD0RF_---1RE_1RF1LF_0RA0LG_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14897_14 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD0LF_0RC1LE_1LF1RA_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD0RF_0LC1RE_1RF1LA_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
