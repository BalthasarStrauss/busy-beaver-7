(* SBC7_13618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13618_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1LD_0RB1RF_1RC---_0RG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13618_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1LD_0RB1RF_1RC---_0RG0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13618_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1LD_0RB1RF_1RC---_1LD0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13618_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RB1RG_1RF---_1RG0RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_13618_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_0RD1LB_1RF1RA_1RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_13618_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RD_1LA1LB_1RF1RA_1RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13618_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD0LC_1RB0LG_0RF---_1LB0RB_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD0RC_1LB0RG_0LF---_1RB0LB_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13618_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD0LC_1RB1LB_1RF0RG_0RA1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD0RC_1LB1RB_1LF0LG_0LA1RB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13618_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD0LC_1RB1LB_1RF0RG_0RA1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD0RC_1LB1RB_1LF0LG_0LA1LG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13618_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD0LC_1RB1LG_1RF---_0RA1RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD0RC_1LB1RG_1LF---_0LA1LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13618_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LF1RD_1RE0RB_0RC1LG_0LD1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13618_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RB1RD_1LA0LD_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13618_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA0LB_1RF1RC_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13618_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA0LB_1RF1RG_0RB0RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13618_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA0LG_1RF1RC_0RB0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
