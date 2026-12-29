(* SBC7_3142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_00 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1LB0LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1RB0RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_01 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1LB0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1RB0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1LB0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1RB0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1LB0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1RB0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3142_04 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1LB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1RB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1LG0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1RG0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_06 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_07 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LB_1LF---_1RG0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RB_1RF---_1LG0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3142_08 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LF_1LF---_1LB0LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RF_1RF---_1RB0RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3142_09 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LF_1LF---_1LB0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RF_1RF---_1RB0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA0RD_1RC1LF_1LF---_1LB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA0LD_1LC1RF_1RF---_1RB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3142_11 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA1RD_0RE---_1LF0RG_0RF1LC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA1LD_0LE---_1RF0LG_0LF1RC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3142_12 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA1RD_0RE---_1LF0RG_1LB1LC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA1LD_0LE---_1RF0LG_1RB1RC_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA1RD_1LE0LF_0RB0RF_1LG0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3142_14 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA1RD_1LE0LF_1LA0RF_1LG0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
