(* SBC7_14010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14010_00 : ~halts (TM_from_str "1RB0LE_1LC---_1RC1RD_0RA0RE_1RF0RF_0LG1RD_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14010_01 : ~halts (TM_from_str "1RB0LE_1LC---_1RD0LB_0RA1LD_1RE0RF_0RC0RG_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14010_02 : ~halts (TM_from_str "1RB0LE_1LC---_1RD0RD_1LC1LE_0LF0RE_1RC1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1LD0LD_1RC1RE_0RF0LE_1LC1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14010_03 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1LD_1RA0RG_1RG0LF_1LE0LF_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14010_04 : ~halts (TM_from_str "1RB0LE_1LC---_1RE1RD_0RA0RE_1RF0RC_0LG1RD_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14010_05 : ~halts (TM_from_str "1RB0LE_1LC---_1RF0LD_0LE0RE_1RC1LG_1LA0LD_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1LF0RD_0RE0LE_1LC1RG_1RA0RD_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14010_06 : ~halts (TM_from_str "1RB0LE_1LC---_1RG1RD_0LE1LA_0LF0RC_0RC0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1LG1LD_0RE1RA_0RF0LC_0LC0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14010_07 : ~halts (TM_from_str "1RB0LE_1LC---_1RG1RD_0LE1LA_0LF0RC_1RD0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1LG1LD_0RE1RA_0RF0LC_1LD0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14010_08 : ~halts (TM_from_str "1RB0LE_1LC---_1RG1RD_0LE1LA_0LF0RE_0RC0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1LG1LD_0RE1RA_0RF0LE_0LC0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14010_09 : ~halts (TM_from_str "1RB0LE_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14010_10 : ~halts (TM_from_str "1RB0LE_1LC0LA_0RA0LD_1LE0RB_0RF0LG_1RD1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RA_0LA0RD_1RE0LB_0LF0RG_1LD1RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14010_11 : ~halts (TM_from_str "1RB0LE_1LC0LB_1LD1RC_0RC0RA_1LF1RD_---1LG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RB_1RD1LC_0LC0LA_1RF1LD_---1RG_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14010_12 : ~halts (TM_from_str "1RB0LE_1LC0LC_1LE0RD_1RG1LC_0LF---_0LD1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RC_1RE0LD_1LG1RC_0RF---_0RD1RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14010_13 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RA1RD_0RF1RE_1LA0LD_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14010_14 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RA1RD_0RF1RE_1LA0LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.
