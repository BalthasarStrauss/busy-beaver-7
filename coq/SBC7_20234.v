(* SBC7_20234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_0RG1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_0RG1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_0RG1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1LD1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1LE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20234_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RG1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RG1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20234_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20234_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20234_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF1LD_0RE1LD_0RC0LB_1RG1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20234_14 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LD_0RE1LG_1RF0LC_1LD0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RD1RD_0LE1RG_1LF0RC_1RD0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
