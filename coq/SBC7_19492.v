(* SBC7_19492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19492_00 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD1RB_---1RE_1LF1RE_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD1LB_---1LE_1RF1LE_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19492_01 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD1RB_0LE1RD_---1RF_1LG0LG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD1LB_0RE1LD_---1LF_1RG0RG_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19492_02 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD1RB_1LE1RD_---1LF_1LG0LG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD1LB_1RE1LD_---1RF_1RG0RG_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19492_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0LG_1LE0RE_0RF0LC_1RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0RG_1RE0LE_0LF0RC_1LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19492_04 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0LG_1LE0RE_0RF0LC_1RB1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0RG_1RE0LE_0LF0RC_1LB1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19492_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LE_1RF1LE_0LF1LC_0LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G D [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19492_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LE_1RF1LE_0LF1LG_0LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G D [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19492_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD0RG_1RE0LB_1RB0RF_0RB---_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19492_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RB_0LF1RE_0RF0LB_1LG0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19492_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RB_0LF1RE_0RF0LE_1LG0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19492_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RD_1RF0LE_1LA0LE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19492_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RE_1RF0LE_1LA0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19492_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RE_1RF0LE_1LA0LE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19492_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RF_1RE0LB_1RB0LC_0RG0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19492_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RF_1RE0LB_1RB0RF_0RB0LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
