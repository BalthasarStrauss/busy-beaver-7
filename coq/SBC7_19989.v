(* SBC7_19989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19989_00 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_0RE0LG_1RF0RB_0LA0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19989_01 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD0LG_1RE---_1LF0LC_1LA1LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RB_1LD0RG_1LE---_1RF0RC_1RA1RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F G [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19989_02 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0RF_1LE1RB_0LB0RA_0LD---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19989_03 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0RF_1LE1RB_0LB1RA_0LD---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19989_04 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1LE_1LE0LF_0LB0RG_0RA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19989_05 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RF_1LE1RB_0LB0RC_0LA---_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19989_06 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RA0LE_0LD0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LA_0LA0RE_0RD0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19989_07 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RA0LE_0LD0LF_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LA_0LA0RE_0RD0RF_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19989_08 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RA0LE_0LD0LF_1RG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LA_0LA0RE_0RD0RF_1LG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19989_09 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RF0LE_1LB1LF_0RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19989_10 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19989_11 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19989_12 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19989_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19989_14 : ~halts (TM_from_str "1RB1LG_1RC0LD_0LD1RD_0LA1RE_0RF---_1LD1RC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_0RD1LD_0RA1LE_0LF---_1RD1LC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
