(* SBC7_6770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6770_00 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_0LA0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6770_01 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_0LC0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6770_02 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_0LC0RF_1RA1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6770_03 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_0LE0RF_1RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_04 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_0RF0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_05 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_1LA0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_06 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_1LC0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_07 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_1LG0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6770_08 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LD_1LC1RE_0LC0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_09 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LD_1LC1RE_0LC0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_10 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LD_1LC1RE_0LC0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_11 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LD_1LC1RE_0LC0RF_1RA1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6770_12 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LD_1LC1RE_0LC0RF_1RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6770_13 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0RD_0LG1RE_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LB0LD_0RG1LE_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6770_14 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RD0LB_0RF0RE_0LD0LC_1RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
