(* SBC7_12722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12722_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF0LG_0RD0RF_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_01 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_0RE0LF_0LC0RA_1RB0LF_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_02 : ~halts (TM_from_str "1RB---_1LC0RA_0LD0LD_1LE0RE_1RF0LC_0LE1RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD0RD_1RE0LE_1LF0RC_0RE1LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_03 : ~halts (TM_from_str "1RB---_1LC0RB_0LD0RC_1RE1LG_1RF0LC_0LB1LC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RD0LC_1LE1RG_1LF0RC_0RB1RC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_04 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LA_0RA1LE_0LF0RD_1LG0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RD1RA_0LA1RE_0RF0LD_1RG0RC_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_05 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LA_0RE1LG_1LF0LC_0RF1RB_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RD1RA_0LE1RG_1RF0RC_0LF1LB_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12722_06 : ~halts (TM_from_str "1RB---_1LC0RB_1RC0LD_1LE0RA_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1LC0RD_1RE0LA_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_07 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE1LA_1RF1LG_0RB0LD_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE1RA_1LF1RG_0LB0RD_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_08 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE1LA_1RF1LG_0RB0LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE1RA_1LF1RG_0LB0RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RB1LB_1RD0LF_0LG0LE_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE1RD_0LB1RB_1LD0RF_0RG0RE_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12722_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LF_0LD0RA_1RG0LG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1RG_1RF1RB_1LG0RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12722_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LG_1RF1RD_0LD0RA_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12722_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0RA_1RD1LG_0LD0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12722_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0RG_1RF0LD_0LD0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
