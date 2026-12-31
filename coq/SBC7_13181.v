(* SBC7_13181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RG_1RA1RG_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF1RD_1RG0RB_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LC0RF_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LF0RG_0RC1RE_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RC_0RF---_1RA1RG_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RB_0RF---_1RG0RB_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13181_06 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RE_0RF---_1RG0LF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13181_07 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RE_0RF---_1RG1LF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13181_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD0RC_1LE1RB_1LG0LF_0LA1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD1RF_0LE---_0LA1LE_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_10 : ~halts (TM_from_str "1RB0LB_0RC0LE_0LD0RE_1RE0RA_1RF1RG_1LA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_11 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD1RF_1LC1LA_0LA1LE_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13181_12 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD0RG_1LA0LF_---1RC_1RB0LC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD0LG_1RA0RF_---1LC_1LB0RC_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13181_13 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RA_0LA---_0RG0RF_0RE---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13181_14 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RA_0LA0RF_0RF1RC_0LG0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
