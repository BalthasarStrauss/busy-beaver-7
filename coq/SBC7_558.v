(* SBC7_558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_558_00 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_558_01 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_558_02 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_558_03 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_558_04 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_558_05 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_558_06 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_558_07 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110010 d1a=- *)
Lemma sbc7_558_08 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RF_1LE0LA_1LF0LE_1LG0LD_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LF_1RE0RA_1RF0RE_1RG0RD_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_558_09 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_558_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_558_11 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF0LG_1LC1LD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_558_12 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF0LG_1LC1RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_558_13 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_558_14 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1LA_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
