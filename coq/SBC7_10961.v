(* SBC7_10961.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10961) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_00 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RC_1RG1LE_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_01 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RC_1RG1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10961_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RF_1RG0LC_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_03 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RG_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_04 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1RE0RG_0LF1LG_1RG1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10961_05 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1LG_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1LG_1RG1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10961_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1LG_1RG1LE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_08 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1LG_1RG1LE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_09 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1RC_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_10 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1RC_1RG1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_11 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1RC_1RG1LE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10961_12 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1LE0RG_0LF1RC_1RG1LE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10961_13 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1RE0RG_0LF1LG_1RG1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10961_14 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1LE0RG_0LF1LG_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
