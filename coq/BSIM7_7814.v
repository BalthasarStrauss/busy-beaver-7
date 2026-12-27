(* BSIM7_7814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35589893695246 ops=31425682 p=12 *)
Lemma bsim_7814_00 : halts (TM_from_str "1RB1LE_1RC0LE_1RD0LG_0LA0RD_1LC1LF_0LE1LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31425698). vm_cast_no_check (eq_refl (Some true)). Qed.
