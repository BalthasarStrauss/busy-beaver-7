(* SBC7_14582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14582_00 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD0RA_---1RE_1RE1LF_1LG0LE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14582_01 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LC1LD_1LF1RE_0LA0RD_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RD_1RC1RD_1RF1LE_0RA0LD_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14582_02 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RF_1LE0RB_1LC0LE_0RA0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14582_03 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RA0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14582_04 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD1RG_1LB1LE_0RB1RF_0LA0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14582_05 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD---_0RE1RC_1LF1RB_0LG0RB_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14582_06 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD0RA_1LD0LB_1LF1RD_1LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD0LA_1RD0RB_1RF1LD_1RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14582_07 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD0RE_1LE1RB_0LB---_0RD1LG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14582_08 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD0RE_1LE1RB_0LB---_0RD1LG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14582_09 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD1RG_1LE1RB_0LB1RA_0RD1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14582_10 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RF_0RB0LE_1LB1RD_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LF_0LB0RE_1RB1LD_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14582_11 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0LE_0LC---_0LF1LE_1RF1RB_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14582_12 : ~halts (TM_from_str "1RB0RB_1RC0RC_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14582_13 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_0LF0RD_1LB0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14582_14 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_0LG0LF_1LB---_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
