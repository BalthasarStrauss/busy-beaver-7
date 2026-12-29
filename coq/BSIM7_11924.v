(* BSIM7_11924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160837367327275 ops=35888781 p=12 *)
Lemma bsim_11924_00 : halts (TM_from_str "1RB0LD_1RC1LD_1LD0RA_0LF1LE_0LG0LA_---1LE_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
