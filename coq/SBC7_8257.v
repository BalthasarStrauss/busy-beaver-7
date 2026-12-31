(* SBC7_8257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8257_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC---_1LF0RB_1RG0RA_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8257_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC---_1LF0RB_1RG0RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8257_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LC_1RD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RC_1LD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LC_1RD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RC_1LD1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8257_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LG_1RD1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RG_1LD1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8257_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LG_1RD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RG_1LD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8257_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA0LG_1RD1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA0RG_1LD1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8257_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA1LG_1RD1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA1RG_1LD1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0LC_1LA1LG_1RD1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0RC_1RA1RG_1LD1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RA_1LA0LC_1RD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LA_1RA0RC_1LD1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RA_1LA0LG_1RD1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LA_1RA0RG_1LD1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RA_1LA0LG_1RD1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LA_1RA0RG_1LD1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RF_1LA0LG_1RD1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LF_1RA0RG_1LD1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RF_1LA0LG_1RD1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LF_1RA0RG_1LD1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8257_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RF_1LF0LG_1RD1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LF_1RF0RG_1LD1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
