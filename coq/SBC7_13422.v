(* SBC7_13422.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13422) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LD_0LE1LG_1RG1LF_1LB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RD_0RE1RG_1LG1RF_1RB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_13422_01 : ~halts (TM_from_str "1RB0LC_0RC0RA_0RD0LB_1LE1RC_1LF---_0LG0LE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_0LD0RB_1RE1LC_1RF---_0RG0RE_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;0;1;1;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_13422_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_0RD0LB_1LE1RC_1LF---_1LG0LE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_0LD0RB_1RE1LC_1RF---_1RG0RE_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_13422_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RF_0LE0LG_1RB1LC_0LE1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LF_0RE0RG_1LB1RC_0RE1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_0LE0RA_0RG1RF_1LB---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13422_05 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE1LG_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13422_06 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE1LG_1RD0LF_1RG1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_07 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RC1RE_1LF1LG_1RC0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_13422_08 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE---_1LF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_09 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE---_1LF0LG_1RC0LE_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_10 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE---_1LF1LC_1RC0LG_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13422_11 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE---_1LF1LG_1RC0LE_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_12 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE---_1LF1LG_1RC0LE_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_13 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE0LC_1LF1LG_1RC0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13422_14 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE0LG_1LF0LF_1RC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
