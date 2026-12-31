(* SBC7_13396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_00 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE1LD_0LE0LG_1RF0LB_1LA0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LE1RD_0RE0RG_1LF0RB_1RA0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13396_01 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE1LD_0LE1LG_1RF0LB_1LA0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LE1RD_0RE1RG_1LF0RB_1RA0RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_02 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RG1LD_0LE1RE_1RF0LB_1LA1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LG1RD_0RE1LE_1LF0RB_1RA1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13396_03 : ~halts (TM_from_str "1RB0LC_0LC0RD_---0LD_0RE1RF_1RA1RB_1LG0RA_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13396_04 : ~halts (TM_from_str "1RB0LC_0LC0RD_0LE1RD_1LE0RG_1RF0LC_1RA0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_05 : ~halts (TM_from_str "1RB0LC_0LC0RD_0RF1LD_0LE0RF_1RF0LG_1LA0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_0LF1RD_0RE0LF_1LF0RG_1RA0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_06 : ~halts (TM_from_str "1RB0LC_0LC0RD_0RF1LD_0LE0RF_1RF0LG_1LA0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_0LF1RD_0RE0LF_1LF0RG_1RA0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_07 : ~halts (TM_from_str "1RB0LC_0LC0RD_0RF1LD_0LE0RF_1RF0LG_1LA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_0LF1RD_0RE0LF_1LF0RG_1RA0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13396_08 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LC_1RE1LG_1LC0RF_1RD0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_09 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0RC_1RE0LE_1LA0RF_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_10 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0RC_1RE0LE_1LF0RG_---0LC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_11 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0RC_1RE0LE_1LF0RG_---0LC_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_12 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0RC_1RE0LE_1LF0RG_---0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_13 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0RC_1RE0LE_1LF0RG_---0LC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13396_14 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0RC_1RE0LE_1LF0RG_---0RG_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
