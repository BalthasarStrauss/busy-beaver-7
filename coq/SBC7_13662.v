(* SBC7_13662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13662_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE1LF_1LF0RA_0LA1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13662_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE1LF_1LF0RC_0LA1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13662_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE1LF_1LF0RC_0LA1RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13662_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE1LF_1LF0RE_0LA1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13662_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE1LG_1LF---_0RD0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13662_05 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE1LG_1LF0RA_0LA---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13662_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_0RE1LG_1LF0RA_0RD---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13662_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_1RE0LB_1LF1LB_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13662_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_1RE0LB_1LF1RA_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13662_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_1RE0LB_1LF1RF_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13662_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_1RE0LG_1LF---_0RF0LA_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13662_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RA_1RE0LG_1LF---_1RE0LA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13662_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RF_1LE0RA_0LA1LE_1LF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1LF_1RE0LA_0RA1RE_1RF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13662_13 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD1RF_1LE1LB_0LA1LE_1LB1RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD1LF_1RE1RB_0RA1RE_1RB1LD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13662_14 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF---_1LA1LA_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF---_1RA1RA_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
