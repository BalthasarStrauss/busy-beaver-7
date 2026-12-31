(* SBC7_12250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_00 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RB_0LD1LE_1LF0LB_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_01 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RB_0LD1LE_1LF0LC_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_02 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RB_0LD1LE_1LF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_03 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RB_0LD1LE_1RF0LB_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12250_04 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RB_0LD1LE_1RF0LC_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12250_05 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RB_0LD1LE_1RF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_06 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1LF0LB_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_07 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1LF0LC_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12250_08 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1LF0LC_1RA1LF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12250_09 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1LF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_10 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1RF0LB_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_11 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1RF0LC_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_12 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1RF0LC_1RA1LF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_13 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RC_0LD1LE_1RF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12250_14 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RD_0LD1LE_1LF0LB_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
