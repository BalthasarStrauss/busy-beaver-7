(* SBC7_7090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7090_00 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LE1LD_0LC1LG_1LF0RF_0RA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RE1RD_0RC1RG_1RF0LF_0LA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_7090_01 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LE1LD_0LC1RG_1LF0RF_0RA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RE1RD_0RC1LG_1RF0LF_0LA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7090_02 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LG1LD_0LE0RG_0LF---_0RB0LE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RG1RD_0RE0LG_0RF---_0LB0RE_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7090_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LD1LC_1LE---_1LF0RF_0RA0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RD1RC_1RE---_1RF0LF_0LA0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7090_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LD1LC_1LE---_1LF0RF_0RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RD1RC_1RE---_1RF0LF_0LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7090_05 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LD1LC_1LE---_1LF0RF_0RA0LG_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RD1RC_1RE---_1RF0LF_0LA0RG_0RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7090_06 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LF1LD_0RB---_0RA1LC_0LG0RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RF1RD_0LB---_0LA1RC_0RG0LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7090_07 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LF1LD_0RB---_0RA1LC_0LG0RE_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RF1RD_0LB---_0LA1RC_0RG0LE_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7090_08 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC0LC_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC0RC_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7090_09 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC0LD_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC0RD_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7090_10 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC0RE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC0LE_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7090_11 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LG1LD_0RB---_0RA1LF_0LC1LD_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0RG1RD_0LB---_0LA1RF_0RC1RD_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7090_12 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RA0LD_1LC0LB_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7090_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RA0LD_1LC0LB_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7090_14 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RA0LD_1LC0LD_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
