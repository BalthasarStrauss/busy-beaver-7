(* SBC7_14191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14191_00 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1LF_0LE0RA_1RB1LC_1RG---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1RF_0RE0LA_1LB1RC_1LG---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14191_01 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1LF_1LE0RB_---1RC_1LA1RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14191_02 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RA_0LE0RA_1RC1LC_1RE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14191_03 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RE_0LE0RA_1RF1LD_0LB0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14191_04 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1LF_0RE0LA_1LB1RA_0LC0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14191_05 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1LF_0RE0LA_1LB1RA_0LC0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14191_06 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD1LG_1RE0LA_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14191_07 : ~halts (TM_from_str "1RB0LF_1LB0LC_0LD1RD_1RE0LE_0RA0LE_1LG0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14191_08 : ~halts (TM_from_str "1RB0LF_1LB0LC_0RD0LA_0LE0RF_1RD1RF_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14191_09 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_1RE0LG_0LF1LA_0LD0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_1LE0RG_0RF1RA_0RD0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14191_10 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_1RE1LG_0LF1LA_0LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_1LE1RG_0RF1RA_0RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14191_11 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD0RE_0RC0LF_1RC1RA_1LG---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RD0LE_0LC0RF_1LC1LA_1RG---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14191_12 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD0RF_0LE1LA_0RA0LG_1RE0RC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14191_13 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD0RF_0LE1LA_0RA0LG_1RE0RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14191_14 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD0RF_0LE1LA_0RA0LG_1RE0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
