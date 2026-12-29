(* SBC7_6659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_00 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RB_1LB0RF_1RA1RD_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_01 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RB_1LD0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_02 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RB_1LD0RF_1RA1RD_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_03 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RB_1RA0RF_0LG1RD_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_04 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RB_1RA0RF_1RA1RD_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RB_1RF0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_06 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RB_1RF0RF_1RA1RD_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RD_0LB0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RD_0LC0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_09 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RD_0LD0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_10 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RD_1LB0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_11 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RD_1LD0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6659_12 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1RD_1RF0RF_1RA1RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6659_13 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1RE0LA_0RF1LA_0LA1RC_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_6659_14 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0RD_1RA0LC_1LE0LF_1LD1LF_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LE0LD_1LA0RC_1RE0RF_1RD1RF_1LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.
