(* SBC7_597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_597_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RA1LE_1LB0RF_1RE0RG_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_597_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RE1RF_0LB0RA_1LD0RG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_597_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RE1RF_0LB0RA_1LD0RG_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LA1LB_1RF1RE_0RD0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LA1LB_1RF1RE_1LB0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_05 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LA1LB_1RF1RE_1LC0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_597_06 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LB0RC_0RA0RF_0RC0RG_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_07 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_1RB1LB_1RF1RE_1LD0RG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1RD_1LA1LB_1RF1RE_0RD0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1RD_1LA1LB_1RF1RE_1LB0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_10 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1RD_1LA1LB_1RF1RE_1LC0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0LE0RD_1LB0RG_1RE1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_597_12 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0LE1LB_1LB0RG_1RE1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_597_13 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_1LE0LC_1LF1LA_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1LF0RD_1RE0RC_1RF1RA_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_597_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0RD_1LA0LE_1LB0RA_1RG1RF_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
