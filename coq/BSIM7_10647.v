(* BSIM7_10647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55834209349475 ops=33805238 p=12 *)
Lemma bsim_10647_00 : halts (TM_from_str "1RB1LG_1LB1RC_---0RD_1LE0RE_1LF0LA_1LA1RG_0LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33805254). vm_cast_no_check (eq_refl (Some true)). Qed.
