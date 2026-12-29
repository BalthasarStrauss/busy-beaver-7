(* SBC7_254.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 254) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_00 : ~halts (TM_from_str "1RB---_0LC1RC_1RG1RD_1LE0RG_1RF0LD_1LA1LF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_254_01 : ~halts (TM_from_str "1RB---_0LC1RD_0LG1RD_0RE0RF_0LF0RC_1LC---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_254_02 : ~halts (TM_from_str "1RB---_0LC1RD_0LG1RD_0RE0RF_0LF0RC_1LC0RA_1RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_254_03 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_254_04 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_254_05 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1RD_1LE0RG_1LA0LF_1RG0LB_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_254_06 : ~halts (TM_from_str "1RB---_0LC1RD_0RG0LD_0LE1RE_1LF1LB_1LA0RG_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_0LG0RD_0RE1LE_1RF1RB_1RA0LG_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1RG1RE_0LF0RG_1RC0LG_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_08 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1RG1RE_1LF0RG_1LC0LE_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_09 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1RG1RE_1LF0RG_1RC0LE_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_254_10 : ~halts (TM_from_str "1RB---_0LC1RD_1LB1LD_1RE0LF_1LG1RC_0LG0RD_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RB1RD_1LE0RF_1RG1LC_0RG0LD_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_11 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_1RC1RF_1LG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_12 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_1RC1RF_1RG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_13 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_1RC1RG_1LF0LC_1LA1LF_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_254_14 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_1RC1RG_1LF0LC_1LA1LF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
