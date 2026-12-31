(* SBC7_14568.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14568) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14568_00 : ~halts (TM_from_str "1RB0RB_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14568_01 : ~halts (TM_from_str "1RB0RB_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE1RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14568_02 : ~halts (TM_from_str "1RB0RB_1LC0LA_0LG1LD_1RE0RB_1RG1RF_0RD0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14568_03 : ~halts (TM_from_str "1RB0RB_1LC0LA_0RF0LD_0LE0LB_1RC0LF_1RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14568_04 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LF0RD_0RF0LE_0LC---_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RD_0RF0LD_0LF0RE_0RC---_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14568_05 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LF1RB_0RF0LE_0LF---_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RD_0RF1LB_0LF0RE_0RF---_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14568_06 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1RB_0LB0LE_0RF1RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14568_07 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1RB_0RF1LE_0RB0LG_1RA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14568_08 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RG0RB_1LE1RA_0RD1LF_0LB---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D G [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14568_09 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LF0LD_0RA---_0RF0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RE_0RF0RD_0LA---_0LF0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14568_10 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LF0RD_---1LA_0RF0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RE_0RF0LD_---1RA_0LF0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14568_11 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LF0RD_1LG1LA_0RF0LC_1RD1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RE_0RF0LD_1RG1RA_0LF0RC_1LD1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14568_12 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RD1LD_0RA1RG_1LF0LA_0LB---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14568_13 : ~halts (TM_from_str "1RB0RB_1LC0LE_1LD1LD_1RE0LF_0LG1RA_1LB1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RE_1RD1RD_1LE0RF_0RG1LA_1RB1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14568_14 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LE0RD_1RA0LC_1LD1LG_0RD1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RF_1RE0LD_1LA0RC_1RD1RG_0LD1LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
