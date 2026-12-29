(* SBC7_523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_00 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_01 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_02 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_03 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_04 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_05 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_06 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_523_07 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE1LG_0RF0LE_1LG1RB_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_523_08 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RF_0LE0LE_0LF1LE_1RA0LG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_523_09 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RG_0LE0LE_1LC1LF_0LG0RD_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_523_10 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1LD_1RE0LF_1LD0RB_1LG1LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_0RD1RD_1LE0RF_1RD0LB_1RG1RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_523_11 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1RG_0RE1LD_1LF1RF_0LG0RA_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_523_12 : ~halts (TM_from_str "1RB---_0RC1RB_0LD1RG_0RE1LD_1LF1RF_0LG0RA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_523_13 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RA_1LC1RE_0LF1LA_1RG0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_523_14 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RA_1RE0LC_0LF1LA_1RG0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
