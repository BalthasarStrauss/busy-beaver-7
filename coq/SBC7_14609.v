(* SBC7_14609.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14609) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_14609_00 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD---_1LE0RA_1RF0LF_0LG1RA_1LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14609_01 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD0RB_0RE0LG_1RF0LC_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD0LB_0LE0RG_1LF0RC_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14609_02 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD0RC_0RE0LG_1RF0LC_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD0LC_0LE0RG_1LF0RC_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14609_03 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD0RE_0RE0LG_1RF0LC_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD0LE_0LE0RG_1LF0RC_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14609_04 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD0RG_1LA1RF_---0LF_1RG0LG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14609_05 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD1RB_0RE0LG_1RF0LC_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD1LB_0LE0RG_1LF0RC_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14609_06 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD1RG_0RE1LA_1RC0LF_1LC---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14609_07 : ~halts (TM_from_str "1RB0RC_0LA1LE_1LD---_0RB0LE_0LF0RE_1RA1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_1RD---_0LB0RE_0RF0LE_1LA1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=011010 d1a=- *)
Lemma sbc7_14609_08 : ~halts (TM_from_str "1RB0RC_0LA1LE_1RD0LG_0RE0RA_0LF1RC_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_1LD0RG_0LE0LA_0RF1LC_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_14609_09 : ~halts (TM_from_str "1RB0RC_0LA1LE_1RD0LG_1LB0RA_0LF1RC_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_1LD0RG_1RB0LA_0RF1LC_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14609_10 : ~halts (TM_from_str "1RB0RC_0LA1LF_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14609_11 : ~halts (TM_from_str "1RB0RC_0LA1LF_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14609_12 : ~halts (TM_from_str "1RB0RC_0LA1LF_0RD---_1RE0RE_0LB1RF_0LG0RG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14609_13 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_1RD0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_1LD0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14609_14 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_1RD0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_1LD0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
