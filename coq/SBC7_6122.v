(* SBC7_6122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_00 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LD_1RB0LD_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_01 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LD_1RB0LD_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_02 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LD_1RB0LD_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6122_03 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LE_0LC0LD_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6122_04 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LE_0LC0LD_0RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6122_05 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LE_0LC0LD_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_06 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LG_1RB0LD_0RB0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_07 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LG_1RB0LD_0RB0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_08 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LG_1RB0LD_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_09 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LG_1RB0LD_0RB1RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_10 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LG_1RB0LD_0RB1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_11 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LG_1RB0LD_0RB1RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_12 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1LG_1RB0LD_0RB1RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_6122_13 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RA1RD_1LE1RG_0LC0LD_0RB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6122_14 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
