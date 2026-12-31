(* SBC7_10266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10266_00 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10266_01 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10266_02 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10266_03 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_1RD1LE_1RD0LF_0LE0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_1LD1RE_1LD0RF_0RE0RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10266_04 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_1RD1LE_1RD0LF_0LE0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_1LD1RE_1LD0RF_0RE0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10266_05 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LG_1RD1LE_1RD0LF_0LE0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RG_1LD1RE_1LD0RF_0RE0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_10266_06 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1RE_0LE0RB_1RA0LF_1LD0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10266_07 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE0LB_1LF0LB_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE0RB_1RF0RB_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10266_08 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE0LB_1LF0LB_0LA0LF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE0RB_1RF0RB_0RA0RF_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10266_09 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE0LB_1LF0LB_0LA0LF_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE0RB_1RF0RB_0RA0RF_0RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10266_10 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE0LB_1LF0LB_0LA0LF_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE0RB_1RF0RB_0RA0RF_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10266_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE0LB_1LF1RD_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE0RB_1RF1LD_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10266_12 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE0LB_1LF1RD_0LA0LF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE0RB_1RF1LD_0RA0RF_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10266_13 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE1LG_1LF0LB_0LA0LF_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE1RG_1RF0RB_0RA0RF_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10266_14 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD---_0RE1RF_1LF0LB_0LA0LF_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD---_0LE1LF_1RF0RB_0RA0RF_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
