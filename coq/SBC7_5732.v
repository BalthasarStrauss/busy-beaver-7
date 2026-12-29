(* SBC7_5732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_5732_00 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LE0LD_1LB---_1RF0LF_0RG0RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] [0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_5732_01 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LE0LD_1LB---_1RF0LF_0RG1RF_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] [0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5732_02 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LF0RD_1LE0RG_0RF1RD_1RE1LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=011001 d1a=01 *)
Lemma sbc7_5732_03 : ~halts (TM_from_str "1RB0RE_0LC0LC_0RG1LD_0LE0LD_1LF---_1RG0LB_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_5732_04 : ~halts (TM_from_str "1RB0RE_0LC0LC_1LE0RD_1RE---_0LF1RG_1RD1LB_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5732_05 : ~halts (TM_from_str "1RB0RE_0LC0LC_1LE1LD_1LB0LG_1RF---_0RD0LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RC_1RE1RD_1RB0RG_1LF---_0LD0RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5732_06 : ~halts (TM_from_str "1RB0RE_0LC0LC_1LF1RD_1RE0RB_0RC1LG_0LD0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5732_07 : ~halts (TM_from_str "1RB0RE_0LC0LC_1LF1RD_1RE1RC_0RC1LG_0LD0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5732_08 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_1LD0RF_0RC---_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5732_09 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_1LD0RF_0RC---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5732_10 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_1LD0RF_0RC---_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5732_11 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_1LF0RF_0RC---_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5732_12 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_1LF0RF_0RC---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5732_13 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_1LF0RF_0RC---_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5732_14 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE0LD_0RB0RD_1RF---_1LG1RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RC_1LE0RD_0LB0LD_1LF---_1RG1LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
