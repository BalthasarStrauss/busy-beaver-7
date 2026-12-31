(* SBC7_9931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9931_00 : ~halts (TM_from_str "1RB1LF_0RC1RA_0RD0RB_1RE1RG_1RF0LA_0LE0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9931_01 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0LC_1RC0RB_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9931_02 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0RE_1RC0RB_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9931_03 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0RG_1RC0RB_0LA0LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9931_04 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0RG_1RC0RB_0LA0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9931_05 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0RG_1RC0RB_0LA0LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9931_06 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_1LC0RE_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9931_07 : ~halts (TM_from_str "1RB1LF_0RC1RB_0LD---_1RE1LA_1LD0RD_0LE0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_0RD---_1LE1RA_1RD0LD_0RE0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9931_08 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LE_1RE1LD_1LC0LA_0RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_0LD0RE_1LE1RD_1RC0RA_0LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9931_09 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LE_1RE1RG_0LA0LG_0LE0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_9931_10 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LE_1RE1RG_0LA0LG_0LE0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9931_11 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LG_1LE1RE_0RA---_0LG0RB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9931_12 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LG_1LE1RE_0RA---_0LG0RB_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9931_13 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LG_1LE1RE_0RA---_0LG0RB_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_9931_14 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0LG_1LE1RE_0RA---_0LG0RG_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
