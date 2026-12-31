(* SBC7_20074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20074_00 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD1LD_1RF0LE_1LA0LE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20074_01 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD1LE_1RF0LE_1LA0LE_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20074_02 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD1RG_1RF0LE_1LD0LC_1RE1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20074_03 : ~halts (TM_from_str "1RB1RC_0LA0RD_1RD---_1LE0RA_1LF0LE_0LA0LG_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LD_1LD---_1RE0LA_1RF0RE_0RA0RG_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20074_04 : ~halts (TM_from_str "1RB1RC_0LA0RD_1RD0LC_1LE1RF_1LC1RB_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20074_05 : ~halts (TM_from_str "1RB1RC_0LA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20074_06 : ~halts (TM_from_str "1RB1RC_0LA0RE_0LD0RB_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20074_07 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD1LE_1LE1RF_0LF1RG_1RB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20074_08 : ~halts (TM_from_str "1RB1RC_0LA0RE_0RD1LE_1LE1RF_0LF1RG_1RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20074_09 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA1LD_1LA0LD_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20074_10 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA1LD_1LA0LD_1RF0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20074_11 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LA1LD_1LA0LD_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20074_12 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD---_0RA0LE_1RF1LG_1RB0RA_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20074_13 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD---_0RA0LE_1RF1LG_1RB0RF_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20074_14 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD---_1RF0LE_1RF1LG_1RB0RA_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
