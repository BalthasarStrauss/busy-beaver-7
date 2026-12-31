(* SBC7_14285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14285_00 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD1LE_1LA1LE_0RF0LC_1LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD1RE_1RA1RE_0LF0RC_1RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14285_01 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14285_02 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14285_03 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD---_1RE0RG_0LE1LA_0LD0RA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD---_1LE0LG_0RE1RA_0RD0LA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_04 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RD_1RE0RG_0LA---_0LA1RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_05 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RE_0LC0RE_1LA0RG_0LA0RD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_06 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RE_0LC0RE_1LA0RG_0LA1RD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_07 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RE_0LC0RE_1LA0RG_0LA1RE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_08 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RE_0LC0RE_1LA1RG_0LA0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_09 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RE_0LC0RE_1LA1RG_0LA1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_10 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RE_0LC0RE_1LA1RG_0LA1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14285_11 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RE_0LC0RG_1LA---_0LA1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14285_12 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB---_0RE1LA_0LF1RF_1LG0RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14285_13 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE1RE_1LA1RB_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14285_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RA_0LA1RE_1LA1RG_1LA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
