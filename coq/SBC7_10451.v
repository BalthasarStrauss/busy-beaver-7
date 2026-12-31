(* SBC7_10451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10451_00 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_0RC0RC_1RG1RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10451_01 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_0RC0RC_1RG1RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_10451_02 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_1LE0RC_1LC1RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_10451_03 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_1LE0RC_1RG0LC_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10451_04 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_1LE0RC_1RG0LG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10451_05 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_1LE0RC_1RG1RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10451_06 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1LD_1RE0LG_1LE0RC_1RG1RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10451_07 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1RD_0LE0RC_1RC0LC_1LD1RG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10451_08 : ~halts (TM_from_str "1RB1RA_0LC---_0RF1RD_0LE0RC_1RC0LC_1LD1RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10451_09 : ~halts (TM_from_str "1RB1RA_0LC---_0RG0LD_1RE1LG_0RF0LF_1RA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10451_10 : ~halts (TM_from_str "1RB1RA_0LC---_0RG1RD_0RE0LD_1LF1RG_1LC0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10451_11 : ~halts (TM_from_str "1RB1RA_0LC---_1LA1RD_1RE0LF_1LD0RG_1LE0LD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1RA1LD_1LE0RF_1RD0LG_1RE0RD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10451_12 : ~halts (TM_from_str "1RB1RA_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_0LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10451_13 : ~halts (TM_from_str "1RB1RA_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10451_14 : ~halts (TM_from_str "1RB1RA_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_1RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
