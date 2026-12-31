(* SBC7_14284.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14284) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_14284_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0RG_0RF---_1LG1LC_0LG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A B [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_14284_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RF_0RE0LD_1RF---_1LA0LG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14284_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RF_0RE1LD_1RF1RG_1LA1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14284_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0LE0RF_---1LA_0LC0RA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0RE0LF_---1RA_0RC0LA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14284_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0LE0RF_---1LA_0LC0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0RE0LF_---1RA_0RC0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14284_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0LE1LA_---1LA_0LC0RA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0RE1RA_---1RA_0RC0LA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14284_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0LE1LA_---1LA_0LC0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0RE1RA_---1RA_0RC0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14284_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0LE1RD_---1LA_0LC0RA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0RE1LD_---1RA_0RC0LA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14284_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0LE1RD_---1LA_0LC0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0RE1LD_---1RA_0RC0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14284_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1LC_0LC0LE_1LB0RF_1RG1LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14284_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_1LE0LD_0LF1LD_1RA0RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14284_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_1LE0LD_0LF1LD_1RA1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14284_12 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD1RF_1RE0LD_1LA0RG_0RE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=110110 d1a=1 *)
Lemma sbc7_14284_13 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RB_1LE1RA_0LA1LC_1LG1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14284_14 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RB_1LE1RA_0RF---_1LE1LG_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
