(* SBC7_4900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_00 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1LC1RE_0LF---_1LG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_01 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1LE0LF_0RD---_1LG0LC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_02 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1LE0LF_0RD---_1LG0LE_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_03 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1LE0LF_0RD---_1LG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_04 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1LE0LF_0RF---_1LG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_05 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE0LD_0LF---_1LG0LF_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_06 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE0LE_0LF---_1LG0LF_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_07 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE0LF_0LD---_1LG0LC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_08 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE0LF_0LD---_1LG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_09 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE0LF_0LD---_1LG0RE_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_10 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE0LF_0LF---_1LG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_11 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE1RE_0LF---_1LG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4900_12 : ~halts (TM_from_str "1RB0RA_1RC1LA_0RD0RG_1RE1RE_1LF0LE_1RA1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4900_13 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RB_---0LE_1LF1LE_0RB0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LB_---0RE_1RF1RE_0LB0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4900_14 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RB_---0LE_1LF1LE_0RG0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LB_---0RE_1RF1RE_0LG0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
