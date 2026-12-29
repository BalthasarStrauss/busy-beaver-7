(* SBC7_2659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_00 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RG_1LF---_1RD0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_01 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RG_1LF---_1RF0LA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_02 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RF_1RE0RG_1LF---_1RB0LA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_03 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RF_1RE1LG_1LE0LA_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2659_04 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA0LF_0LE0RB_1RF1LC_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA0RF_0RE0LB_1LF1RC_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2659_05 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA0RF_1LE0LA_1RB0RE_1RG---_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2659_06 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA0RF_1LE0LA_1RB0RE_1RG---_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2659_07 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA0RF_1LE0LA_1RB0RE_1RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_08 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RD_1RG1RE_0RF0LA_0RB---_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_09 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_10 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RF_1RA0LE_1RB0LB_0RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2659_11 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD0RF_0LE0RC_0RA1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD0LF_0RE0LC_0LA1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2659_12 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD0RF_0LE0RF_1LG1LF_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD0LF_0RE0LF_1RG1RF_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2659_13 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD0RF_0LE1LB_1LG1LF_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD0LF_0RE1RB_1RG1RF_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_2659_14 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD0RF_1LA0LE_1RB0LC_0RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD0LF_1RA0RE_1LB0RC_0LE1LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
