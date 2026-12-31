(* SBC7_19142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19142_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1LA1RF_0RA1LG_0LE1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1RA1LF_0LA1RG_0RE1RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19142_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_0LE0LG_1RF0LG_0RA---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19142_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LD_0LE1LB_1RF0LG_0RA---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19142_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0LB1RG_1RF0LF_0RB0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19142_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0LE1RC_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19142_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0LE1RC_1RF0LG_0RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19142_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RB0LD_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19142_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RB0LF_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19142_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC0LE_0RA0RG_0LE1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19142_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC0LE_0RA0RG_0LE1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19142_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC0LE_0RA0RG_1RB1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19142_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RB_0RA0RG_0LE0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19142_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RB_0RA0RG_0LE1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19142_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RB_0RA0RG_0LE1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19142_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RB_0RA0RG_1RB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
