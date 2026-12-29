(* SBC7_1628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=101 *)
Lemma sbc7_1628_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RG0LD_1LE---_1RB1LB_0RA0LC_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LG0RD_1RE---_1LB1RB_0LA0RC_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0LB_0RG0RF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0RB_0LG0LF_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0LB_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0RB_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1628_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0LB_1RG0RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0RB_1LG0LF_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0LB_1RG1RE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0RB_1LG1LE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0RD_0RG0RF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0LD_0LG0LF_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0RD_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0LD_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0RD_1RG1RE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0LD_1LG1LE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1628_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0RB0RG_1RE1RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1628_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0RB1RC_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0RC0LB_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0LC0RB_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1628_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0RC0LB_1RG0RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0LC0RB_1LG0LF_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0RD_---0LE_0LC---_0RG0RA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0LD_---0RE_0RC---_0LG0LA_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0RD_---0LE_0LC0LC_1RG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0LD_---0RE_0RC0RC_1LG0LA_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1628_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0RD_---0LE_0LC0LC_1RG0RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0LD_---0RE_0RC0RC_1LG0LF_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
