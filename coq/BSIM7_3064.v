(* BSIM7_3064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20679614381820 ops=36683785 p=12 *)
Lemma bsim_3064_00 : halts (TM_from_str "1RB1RF_1LC0LA_---1LD_1LE1LD_1LF1LG_1RA0RA_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36683801). vm_cast_no_check (eq_refl (Some true)). Qed.
