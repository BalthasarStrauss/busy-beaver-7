(* SBC7_16663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16663_00 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE1LA_0LF0RB_1RC1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE1RA_0RF0LB_1LC1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_01 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE1LA_0LF0RB_1RG1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE1RA_0RF0LB_1LG1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_02 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD0LE_1LE1RB_0LF---_1RB1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD0RE_1RE1LB_0RF---_1LB1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_03 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD1RE_1LE1RA_0LF---_0RB0LC_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_04 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD1RE_1LE1RA_0LF---_1RB0LC_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16663_05 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LB_0RE0LF_1LB---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16663_06 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LB_0RE0LF_1LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16663_07 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16663_08 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16663_09 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LC_1LE1RF_1LA1LB_1RG---_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_10 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_11 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE1LF_0LF---_0RB1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE1RF_0RF---_0LB1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_12 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE1LF_0LF---_0RB1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE1RF_0RF---_0LB1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_13 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE1LF_0LF---_0RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE1RF_0RF---_0LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16663_14 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE1LF_0LF---_0RB1LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE1RF_0RF---_0LB1RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
