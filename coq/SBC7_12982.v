(* SBC7_12982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_00 : ~halts (TM_from_str "1RB0LA_0LC1LE_0LE0RD_1RE---_1LF0RG_1RC1LA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_12982_01 : ~halts (TM_from_str "1RB0LA_0LC1LF_0RE1LD_1LE1LB_1RF0LA_1RA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RF_0LE1RD_1RE1RB_1LF0RA_1LA0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12982_02 : ~halts (TM_from_str "1RB0LA_0LC1LF_1LD0LB_1LE0RB_1RF---_1LA0RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RF_1RD0RB_1RE0LB_1LF---_1RA0LG_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_12982_03 : ~halts (TM_from_str "1RB0LA_0LC1LF_1LD1LB_1LE1RA_1LA---_1RG0RF_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RF_1RD1RB_1RE1LA_1RA---_1LG0LF_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_04 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LG_0RF---_1LF0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12982_05 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_0LE0RA_1RG0LF_0RG1LD_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_06 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RB_0RA1RB_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_07 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RB_0RA1RB_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_08 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RB_0RA1RB_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_09 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RG_0RA1RB_0RD1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_10 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE1LG_0RA0RB_0RD1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12982_11 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA1RF_1LG1LE_1RC0LA_0RG---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12982_12 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD0LE_0LE0RG_1LF0RC_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12982_13 : ~halts (TM_from_str "1RB0LA_0RC0RA_0RD0LE_1LB0RG_1LF1LB_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_12982_14 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LD_1LE0LB_1LG1LF_1LB0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.
