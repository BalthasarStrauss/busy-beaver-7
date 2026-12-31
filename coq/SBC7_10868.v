(* SBC7_10868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10868_00 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE0RD_1LB1LA_1LE0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE0LD_1RB1RA_1RE0RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10868_01 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE1LG_1LB1LA_1LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE1RG_1RB1RA_1RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10868_02 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE1RB_1LB1LA_1LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE1LB_1RB1RA_1RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10868_03 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE1RB_1LB1LA_1LE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE1LB_1RB1RA_1RE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10868_04 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LB1LF_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10868_05 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10868_06 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10868_07 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LG1LF_0RA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10868_08 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LG1LF_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10868_09 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1LF_0RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10868_10 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1LF_0RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10868_11 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1LF_0RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10868_12 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1LF_0RA1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10868_13 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1LF_0RA1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10868_14 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1LF_0RA1RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.
