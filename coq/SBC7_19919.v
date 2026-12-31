(* SBC7_19919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19919_00 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD0RF_1LE1RB_0LB1RA_0LD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19919_01 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1LE_1LE1RB_0RA0RF_0LB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19919_02 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1LF_1LE0LE_0RA0RG_0LB0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19919_03 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RG_1LE1RB_0RA0RC_0LB0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_19919_04 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_0RF0LE_1LB1LF_0RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19919_05 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19919_06 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19919_07 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19919_08 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_1RF0LE_1LB1LF_0RB0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19919_09 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RG_1LG1LE_0LG0RA_0LC---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RC_1RD0LG_1RG1RE_0RG0LA_0RC---_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19919_10 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB0LG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19919_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB0LG_0RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19919_12 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB0LG_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19919_13 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB1LG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19919_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RC_1LE0RB_0LA---_0RB1LG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
