(* SBC7_6768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6768_00 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RA0LD_1LE1RE_0RF0RF_1RD0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_01 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RA0LD_1LE1RF_1RB0LD_0LE0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6768_02 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RA1RB_1LB0LE_1LF0RC_0RB---_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LA1LB_1RB0RE_1RF0LC_0LB---_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6768_03 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RA1RB_1LB0LE_1LF0RC_1LB---_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LA1LB_1RB0RE_1RF0LC_1RB---_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_04 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LA0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_05 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LA0RF_1RA1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_06 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LA0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_07 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LA0RF_1RA1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_08 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LA0RF_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_09 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LC0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_10 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LC0RF_1RA1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_11 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LC0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_12 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LC0RF_1RA1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6768_13 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LC0RF_1RA1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6768_14 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0LC0RF_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
