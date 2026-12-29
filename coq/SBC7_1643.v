(* SBC7_1643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1643_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0RD_---1LC_1LF0LE_0LG0LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0LD_---1RC_1RF0RE_0RG0RD_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_1643_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE1LD_0RA0RA_1RF1RD_1RD---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_1643_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0RD_---0RE_1LC1LG_0LG0LC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0LD_---0LE_1RC1RG_0RG0RC_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1643_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0RD_---0RE_1LC1RA_0LG0LC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0LD_---0LE_1RC1LA_0RG0RC_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1643_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0RD_---0RE_1LC1RA_0LG0LC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0LD_---0LE_1RC1LA_0RG0RC_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1643_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_0RE---_0LF0RA_1LA0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_0LE---_0RF0LA_1RA0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101101 d1=111101 d1a=- *)
Lemma sbc7_1643_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_1LE---_1LF1RA_1LB0LF_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_1RE---_1RF1LA_1RB0RF_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1643_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RA0LD_1LE0RC_1RF0LD_0RA0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1643_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RA0LD_1LE0RF_1RF0LD_0RA0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1643_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RC1RD_0RA1LE_---0LF_1LA1LD_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_1643_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RD0LD_1RC0LE_1LF---_0LG1LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0LD0RD_1LC0RE_1RF---_0RG1RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1643_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE0LD_0RB---_0LF1LF_1LA1RD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0LE0RD_0LB---_0RF1RF_1RA1LD_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1643_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1LD_0RA0LG_0RD0LF_1LA1RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1643_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RE1LD_0RA1LG_0RD0LF_1LA1RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1643_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_0RF0LB_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_0LF0RB_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
