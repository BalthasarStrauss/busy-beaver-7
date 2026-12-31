(* SBC7_19799.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19799) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19799_00 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1RF_1LE1RB_0LB1LC_0LA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19799_01 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RF_0LA1LE_---0RB_1RG1RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19799_02 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD0LF_1RE1RA_1LC0RG_1LE1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD0RF_1LE1LA_1RC0LG_1RE1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [1] [1] [1] [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_19799_03 : ~halts (TM_from_str "1RB1LE_1RC0LD_0LB1RF_1RA1LD_0RC0LB_0RG0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19799_04 : ~halts (TM_from_str "1RB1LE_1RC0LD_0RD1RC_1LE0RB_0LF---_1LC1LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19799_05 : ~halts (TM_from_str "1RB1LE_1RC0LD_0RD1RC_1LE0RB_0LF---_1LC1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19799_06 : ~halts (TM_from_str "1RB1LE_1RC0LD_0RD1RC_1LE0RB_0LF---_1RB1LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19799_07 : ~halts (TM_from_str "1RB1LE_1RC0LD_0RD1RC_1LE0RB_0LF---_1RB1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19799_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RF_0LF1RE_0LB0RC_0LG0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD0LF_0RF1LE_0RB0LC_0RG0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19799_09 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RG_0LF1RE_0LB0RC_0LA0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD0LG_0RF1LE_0RB0LC_0RA0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19799_10 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RG_0LF1RE_0LB0RC_1RD0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD0LG_0RF1LE_0RB0LC_1LD0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19799_11 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RB_0LF1RE_0LB0RC_0LG0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LB_0RF1LE_0RB0LC_0RG0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19799_12 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RB_0LF1RE_0LB0RC_1LG0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LB_0RF1LE_0RB0LC_1RG0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19799_13 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RG_0LA0RE_0LB0LF_1RG---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LG_0RA0LE_0RB0RF_1LG---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19799_14 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RG_0LA0RE_0LB0LF_1RG---_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LG_0RA0LE_0RB0RF_1LG---_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
