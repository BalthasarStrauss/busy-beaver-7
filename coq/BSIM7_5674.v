(* BSIM7_5674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160837367327275 ops=35888781 p=12 *)
Lemma bsim_5674_00 : halts (TM_from_str "1RB0LF_1RC1LD_1LD0RA_---1LE_0LG0LA_0LD1LE_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
