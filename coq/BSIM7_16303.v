(* BSIM7_16303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10334370647586 ops=21242194 p=8 *)
Lemma bsim_16303_00 : halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA0RA_0RF1LA_0LB1RF_1LF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.
