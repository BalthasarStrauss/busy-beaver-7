(* SBC7_18743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18743_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1LE_0LE---_0RA1LA_1LG0LE_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18743_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1LE_0LE---_0RA1LA_1RD0LE_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18743_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RD_0LE0RB_1LA1RF_0RD0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18743_03 : ~halts (TM_from_str "1RB0LG_0LB0LC_0RD---_1RE1LF_0RF0LA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0RC_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18743_04 : ~halts (TM_from_str "1RB0LG_0LB0RC_0RD---_0RE0RB_1LF1RG_0LG1RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18743_05 : ~halts (TM_from_str "1RB0LG_0LB0RC_0RD---_1RE1LF_0RF0LA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18743_06 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1RE_0LE---_1RF0LA_0RC0RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18743_07 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD---_0LE1RG_1RA1LF_0LD1LE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G C [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18743_08 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD0LE_0RE0RD_0LF0RC_1RG---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18743_09 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD0LA_1LA0RE_1RF0LD_0RD0RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18743_10 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD0LA_1LA0RE_1RF0LG_0RD0RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_18743_11 : ~halts (TM_from_str "1RB0LG_0LB1RC_0RD---_0RE1RE_1RF0LB_1LA0RB_0LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18743_12 : ~halts (TM_from_str "1RB0LG_0LB1RC_0RD---_1RE1LF_0RF0LA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1LC_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18743_13 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD---_0LE0RA_0RC1RF_1LA1RE_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18743_14 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD---_1LE0RA_0RG0LF_1RA0LG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
