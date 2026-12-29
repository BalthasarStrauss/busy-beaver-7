(* SBC7_2837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2837_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RG_0RA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2837_01 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RG_0RA0LF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2837_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RG_0RA1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2837_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RG_0RA1LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2837_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RG_0RA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2837_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RG_0RA1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2837_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1RE0LB_0RB1RG_0RA1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_2837_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RF_1LB0RE_1RC---_1RG1LA_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2837_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1LB0RE_1RB---_0LA1LD_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LG_1RB0LE_1LB---_0RA1RD_1LC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2837_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1LB0RE_1RB---_0LA1LD_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LG_1RB0LE_1LB---_0RA1RD_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2837_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB0LE_1RC0LB_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2837_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB0LE_1RC0LB_---0RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2837_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB0LE_1RC0LE_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2837_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB0LE_1RC0LE_---0RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2837_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB1LE_0LD1LB_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
