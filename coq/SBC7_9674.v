(* SBC7_9674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9674_00 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE0RC_0RA0LB_1LC0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE0LC_0LA0RB_1RC0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9674_01 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE0RC_0RA0LB_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE0LC_0LA0RB_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9674_02 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE0RG_0RA0LB_1LC0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE0LG_0LA0RB_1RC0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9674_03 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE0RG_0RA0LB_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE0LG_0LA0RB_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9674_04 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE1LF_0RA0LB_1LC0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE1RF_0LA0RB_1RC0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9674_05 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE1LF_0RA0LB_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE1RF_0LA0RB_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9674_06 : ~halts (TM_from_str "1RB1LF_0LC---_1RF1LD_0LE1RA_1LC0LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1LF1RD_0RE1LA_1RC0RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9674_07 : ~halts (TM_from_str "1RB1LF_0LC---_1RF1RD_0RE0LC_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9674_08 : ~halts (TM_from_str "1RB1LF_0LC---_1RF1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9674_09 : ~halts (TM_from_str "1RB1LF_0LC---_1RF1RD_0RE0LE_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_9674_10 : ~halts (TM_from_str "1RB1LF_0LC0LA_0LA1RD_0RE0LB_0RF0LC_1LG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RA_0RA1LD_0LE0RB_0LF0RC_1RG0LC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9674_11 : ~halts (TM_from_str "1RB1LF_0LC0LA_0RE1RD_0RC---_1LF1RA_0LG1RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9674_12 : ~halts (TM_from_str "1RB1LF_0LC0LA_0RF1RD_0RE---_1LF1RC_0LA0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9674_13 : ~halts (TM_from_str "1RB1LF_0LC0LA_0RF1RD_0RE1LG_1LF1RC_0LA0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9674_14 : ~halts (TM_from_str "1RB1LF_0LC0LA_0RG1RD_0RE---_1LF1RC_0LA1RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
