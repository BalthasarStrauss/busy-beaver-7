(* SBC7_7726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7726_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0RE_1LE0RD_0LB1LG_1RB0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0LE_1RE0LD_0RB1RG_1LB0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7726_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1LE0RB_1RA0RA_0RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7726_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1LE0RB_1RA0RA_0RE1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7726_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1LE0RG_1RA0RA_0RE1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7726_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1LE1RG_1RA0RA_0RE1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB0RF_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB0LF_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB0RF_0RG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB0LF_0LG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB0RF_0RG0LF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB0LF_0LG0RF_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB0RF_0RG1RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB0LF_0LG1LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB0RF_0RG1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB0LF_0LG1LE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB1RE_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB1LE_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB1RE_0RG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB1LE_0LG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB1RE_0RG0LF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB1LE_0LG0RF_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB1RE_0RG1RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB1LE_0LG1LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7726_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB1RF_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB1LF_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
