(* SBC7_13209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13209_00 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA0RB_1RE---_1LF0RF_1RG0LA_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13209_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LF0RF_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13209_02 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_0LC0RA_0RF---_1LB1RG_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13209_03 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LF_1RB0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RF_1LB0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13209_04 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RD_1LE0RA_1RA1LF_1LB0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LD_1RE0LA_1LA1RF_1RB0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13209_05 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RD_1LE0RA_1RA1LF_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LD_1RE0LA_1LA1RF_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13209_06 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_1RC1LE_1RF1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_1LC1RE_1LF1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13209_07 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RG_0RA1RB_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13209_08 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RB_0RA0RB_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13209_09 : ~halts (TM_from_str "1RB0LA_0RC0RD_1RD1LF_0RE0LG_1LB1RA_0LC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13209_10 : ~halts (TM_from_str "1RB0LA_0RC1LA_0RD0RA_1LD1LE_0LF---_0LG0LD_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_0LD0LA_1RD1RE_0RF---_0RG0RD_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13209_11 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA0LA_0RF---_1LC0RB_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13209_12 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RE_0RF---_0LG0RB_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13209_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RF_0RD0LA_0RG---_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13209_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1RC1LA_0RF1RG_1LA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
