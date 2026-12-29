(* SBC7_191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_191_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LF0LD_1RE0RE_1LB1RG_1RB1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LF0RD_1RE0LC_1LD1RB_1LD0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RF0LD_1LE0RC_1RD1LB_1RD0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_191_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_0RE1RD_1LB0RG_0RE1LF_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_191_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_1RE0RF_0RC0LG_1LE0RA_0LF1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_04 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB0LG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_05 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_06 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LD_1LF1RG_0LC---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_07 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_08 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_09 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_10 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_12 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_13 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_191_14 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
