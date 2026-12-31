(* SBC7_18517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_00 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF1RG_1LC1RA_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_01 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LG_0RF1LD_1LD1RA_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LG_0RF1LD_1LG1RA_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_03 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE1LG_0RF0LE_1LC1RA_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_04 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE1RG_0RF1LG_1LC1RA_0LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_05 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF0LE_1LC1RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_06 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF0LE_1LC1RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_07 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF1LC_1LC1LD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_08 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF1LC_1LC1RA_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_09 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF1LC_1LC1RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_10 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF1LG_1LC1RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_11 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF1LG_1LG1RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LA_0RF1RF_1LC1RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LG_0RF1LD_1LD1RA_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18517_14 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RE0LG_0RF1LD_1LG1RA_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
