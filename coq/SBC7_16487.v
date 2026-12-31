(* SBC7_16487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16487_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LD_1RF---_1LF1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16487_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LF_1RF---_0LG1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16487_02 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LF_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16487_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB0LF_1RF---_1LA1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16487_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB1LG_1LF---_0RG0LC_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16487_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0RD_0RB1LG_1LF---_0RG0LD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16487_06 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1LD_0RB0LC_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16487_07 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1LD_0RB0LC_1RF---_1LD0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16487_08 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1LD_0RB0LD_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16487_09 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1LD_0RB0LF_1RF---_1LA0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16487_10 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1RD_0LB0LE_0RF0LC_1RC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA1LD_0RB0RE_0LF0RC_1LC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A B [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16487_11 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1RD_0LB0LE_0RF0RD_1RC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA1LD_0RB0RE_0LF0LD_1LC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A B [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16487_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1RD_0LE0LF_1LC0RF_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA1LD_0RE0RF_1RC0LF_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16487_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD0LC_1LA0LA_1RF1LA_1LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD0RC_1RA0RA_1LF1RA_1RC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16487_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LE1LD_1LE---_1RF0RG_0RA0RE_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_1RE1RD_1RE---_1LF0LG_0LA0LE_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
